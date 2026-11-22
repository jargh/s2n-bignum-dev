(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_handshake_consume_initiation_spec.ml, as    *)
(* for AArch64. The code gives up in eight ways, which join two tails:       *)
(* before the lookup (no static identity, a zero Diffie-Hellman result, the  *)
(* static key not decrypting, no peer) the tail with no peer, and after it   *)
(* (a zero precomputed secret, the timestamp not decrypting, a replay, a     *)
(* flood) the tail that drops the reference to the peer. Both zero the key,  *)
(* hash and chaining key on the stack and release the lock of the static     *)
(* identity, as the success path does after updating the handshake. On       *)
(* x86-64 handshake_init is called and the two other calls of mix_hash are   *)
(* inlined (WG_MIXH_TAC of noise_common.ml), the bool results of the callees *)
(* are the low bytes of RAX (named as they come), and the replay and flood   *)
(* checks are two branches. The values of the Noise steps are named as they  *)
(* come, with the abbreviations in the expanded forms of the definitions, so *)
(* that the results of wg_consume_initiation_kernel can be found by          *)
(* rewriting with them.                                                      *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_handshake_consume_initiation_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_HANDSHAKE_CONSUME_INITIATION_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_handshake_consume_initiation";
    layout_range "plt_down_read"; layout_range "plt_up_read";
    layout_range "plt_memcmp"; layout_range "plt_ktime_get_coarse_with_offset";
    layout_range "plt_down_write"; layout_range "plt_up_write";
    layout_range "plt_wg_peer_put"];;

let CC_EXEC = WIREGUARD_NOISE_HANDSHAKE_CONSUME_INITIATION_GCC13_O2_EXEC;;

let cc_sim th = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CC_EXEC,0,wireguard_gcc13_O2_mc,th);;

let CC_HSINIT_TAC =
  cc_sim WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CC_EPH_TAC =
  cc_sim WIREGUARD_MESSAGE_EPHEMERAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CC_MIX_DH_TAC =
  cc_sim WIREGUARD_MIX_DH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CC_DEC_TAC =
  cc_sim WIREGUARD_CHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CC_MEMNEQ_TAC =
  cc_sim WIREGUARD_CRYPTO_MEMNEQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* kdf with the outputs d1 and d2 only (mix_precomputed_dh).                 *)

let CC_KDF_TAC =
  cc_sim (KDF_SPECIALIZE_RULE WIREGUARD_KDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`d1:int64`; `d2:int64`; `word 0:int64`; `data:int64`;
            `word 32:int64`; `word 0:int64`; `datalen:int64`]);;

(* The arguments of the callees. The key on the stack at stackpointer + 4176 *)
(* is pushed for chacha20poly1305_decrypt, and given by value.               *)

let cc_ret = [`read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let cc_dec_args kb ct adb =
  [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
   `read R9 s`; `word_add stackpointer (word 4176):int64`; kb; ct; adb;
   `pob:int64`; `phb:int64`;
   `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cc_ret;;

(* The kernel's consumption gives up if consume_initiation_static does.      *)

let WG_CONSUME_INITIATION_KERNEL_STATIC_NONE = prove
 (`!spriv spub msg peer ss lts lic now.
     wg_consume_initiation_static spriv spub msg = NONE
     ==> wg_consume_initiation_kernel spriv spub msg peer ss lts lic now =
         NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[wg_consume_initiation_kernel]);;

(* An option that is not NONE is SOME of something.                          *)

let CC_OPTION_SOME = prove
 (`!x:A option. ~(x = NONE) ==> ?a. x = SOME a`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setup, as for create_initiation. With stackpointer 4504 below the     *)
(* entry stack pointer, the frame is at stackpointer + 4128: the timestamp   *)
(* at + 4164, the key at + 4176, the chaining key at + 4208, the hash at     *)
(* + 4240, the static key at + 4272, the ephemeral key at + 4304 and the     *)
(* BLAKE2s state at + 4336.                                                  *)
(* ------------------------------------------------------------------------- *)

let CC_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`src:int64`; `wg:int64`; `msg:byte list`; `spub:byte list`;
    `spriv:byte list`; `hid:bool`; `tbl:int64`; `peer:int64`;
    `ss:byte list`; `lts:byte list`; `lic:int64`; `pob:int64`; `phb:int64`;
    `mset:int64`; `mcpy:int64`; `cfn:int64`; `drd:int64`; `urd:int64`;
    `dwr:int64`; `uwr:int64`; `mcmp:int64`; `ktc:int64`; `wpp:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4504 THEN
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
    `memcmp_contract mcmp ea el ev`,"memcmp";
    `ktime_get_coarse_with_offset_contract ktc ea el ev`,"ktime";
    `wg_peer_put_contract wpp ea el ev`,"wg_peer_put"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 4176) = word 0:int64) /\
                ~(word_add stackpointer (word 4208) = word 0:int64)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC WG_NONZERO_OFFSET THEN
    EXISTS_TAC `4512` THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The tail, from join2 (at step k): zeroing the stack copies, up_read of    *)
(* the identity's lock and the return, with wg_peer_put of the peer (put     *)
(* the label of its contract, for NULL or not) if the result is NULL. The    *)
(* code gives up from join1 (before the lookup) or join4 (after it, with the *)
(* reference dropped), at step n, as wg_consume_initiation_kernel does,      *)
(* proved by none_tac (for any time, with the theorems rths for the          *)
(* assumption, or for the time now1).                                        *)
(* ------------------------------------------------------------------------- *)

let CC_TAIL_TAC k put =
  WG_STEPS_TAC CC_EXEC (k--(k+13)) THEN WG_PLT_TAC CC_EXEC (k+13) THEN
  WG_CALL_TAC "up_read" CC_EXEC (`read RDI s` :: cc_ret) (k+15) THEN
  WG_STEPS_TAC CC_EXEC ((k+16)--(k+17)) THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  (match put with
     Some lab ->
       WG_STEPS_TAC CC_EXEC [k+18; k+19] THEN WG_PLT_TAC CC_EXEC (k+19) THEN
       (if lab = "wg_peer_put_1"
        then WG_CALL_TAC lab CC_EXEC cc_ret (k+21)
        else WG_CALL_TAC lab CC_EXEC (`read RDI s` :: cc_ret) (k+21)) THEN
       WG_STEPS_TAC CC_EXEC ((k+22)--(k+31))
   | None -> WG_STEPS_TAC CC_EXEC ((k+18)--(k+26))) THEN
  ENSURES_FINAL_STATE_TAC;;

let CC_FAIL_TAC put none_tac rths n =
  WG_STEPS_TAC CC_EXEC [n; n+1] THEN CC_TAIL_TAC (n+2) (Some put) THEN
  SUBGOAL_THEN
   `!now. wg_consume_initiation_kernel spriv spub msg peer ss lts lic now =
          NONE`
   (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE rths th)) THENL
   [GEN_TAC THEN none_tac; ALL_TAC] THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN CONV_TAC WORD_REDUCE_CONV;;

let CC_FAIL1_TAC = CC_FAIL_TAC "wg_peer_put_1";;

let CC_FAIL4_TAC = CC_FAIL_TAC "wg_peer_put_2";;

let CC_FAIL4N_TAC none_tac n =
  WG_STEPS_TAC CC_EXEC [n; n+1] THEN
  CC_TAIL_TAC (n+2) (Some "wg_peer_put_2") THEN
  SUBGOAL_THEN
   `wg_consume_initiation_kernel spriv spub msg peer ss lts lic now1 = NONE`
  ASSUME_TAC THENL [none_tac; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXISTS_TAC [`now1:int64`; `now1:int64`] THEN
  ASM_REWRITE_TAC[distinctness "option"];;

(* No static identity: the result 0.                                         *)

let CC_NOID_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~hid`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  WG_STEPS_TAC CC_EXEC (43--44) THEN
  CC_TAIL_TAC 45 (Some "wg_peer_put_1") THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* The branch on the low byte of the result r of a call (by test al, al).    *)

let CC_BOOL_RIP_TAC r =
  WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = mk_comb(`word_zx:int64->byte`,r)
        with Failure _ -> false)
    then WG_RIP_REWRITE_TAC[th] else failwith "CC_BOOL_RIP_TAC");;

(* A decryption dec that is not NONE: its plaintext, named name, of length   *)
(* n, and the fact about it from the postcondition of the decryption.        *)

let CC_DECRYPTED_TAC dec name n =
  let neg = mk_neg(mk_eq(dec,`NONE:(byte list)option`))
  and someq = mk_eq(dec,mk_comb(`SOME:byte list->(byte list)option`,name))
  and leq = mk_eq(mk_comb(`LENGTH:byte list->num`,name),mk_small_numeral n) in
  X_CHOOSE_TAC name (MP (ISPEC dec CC_OPTION_SOME) (ASSUME neg)) THEN
  SUBGOAL_THEN leq ASSUME_TAC THENL
   [MP_TAC(MATCH_MP WG_AEAD_DECRYPT_LENGTH (ASSUME someq)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && can (find_term ((=) dec)) (concl th)
    then ASSUME_TAC(REWRITE_RULE[ASSUME leq]
                     (MP (SPEC name th) (ASSUME someq)))
    else failwith "CC_DECRYPTED_TAC");;

(* ------------------------------------------------------------------------- *)
(* The inlined calls of mix_hash (WG_MIXH_TAC of noise_common.ml), with the  *)
(* hash at stackpointer + 4240 and the BLAKE2s state at stackpointer + 4336. *)
(* ------------------------------------------------------------------------- *)

let cc_st = `word_add stackpointer (word 4336):int64`;;

let CC_MIXH_TAC = WG_MIXH_TAC CC_EXEC cc_st;;

(* ------------------------------------------------------------------------- *)
(* handshake_init: the chaining key and hash from the data, and the static   *)
(* public key mixed into the hash.                                           *)
(* ------------------------------------------------------------------------- *)

let CC_INIT_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `hid:bool`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  WG_STEPS_TAC CC_EXEC (43--46) THEN
  CC_HSINIT_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `spub:byte list`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cc_ret) 47;;

(* ------------------------------------------------------------------------- *)
(* The fields of the message, message_ephemeral, and mix_dh with the static  *)
(* private key (its result as the variable rdh), the values named (ee, ck1,  *)
(* h1, then ck2 and k1).                                                     *)
(* ------------------------------------------------------------------------- *)

let CC_MSG_FACTS_TAC s =
  MAP_EVERY (fun (i,k) ->
    MP_TAC(SPECL [`src:int64`; `msg:byte list`; `116`; mk_small_numeral i;
                  mk_small_numeral k; s] WG_READ_BYTES_SUBLIST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC])
   [4,4; 8,32; 40,48; 88,28] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(8,32) (msg:byte list)) = 32 /\
                LENGTH(SUB_LIST(40,48) (msg:byte list)) = 48 /\
                LENGTH(SUB_LIST(88,28) (msg:byte list)) = 28`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let CC_EPH_DH_TAC =
  CC_MSG_FACTS_TAC `s47:x86state` THEN
  ASSUME_TAC(SPECL [`wg_h0`; `spub:byte list`] LENGTH_WG_MIX_HASH) THEN
  ASSUME_TAC LENGTH_WG_CK0_H0 THEN
  WG_STEPS_TAC CC_EXEC (48--52) THEN
  CC_EPH_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
     `SUB_LIST(8,32) (msg:byte list)`; `wg_ck0`; `wg_mix_hash wg_h0 spub`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cc_ret) 53 THEN
  ABBREV_TAC `ee = SUB_LIST(8,32) (msg:byte list)` THEN
  ABBREV_TAC `ck1 = FST(wg_ephemeral (wg_ck0,wg_mix_hash wg_h0 spub) ee)` THEN
  ABBREV_TAC `h1 = SND(wg_ephemeral (wg_ck0,wg_mix_hash wg_h0 spub) ee)` THEN
  SUBGOAL_THEN `LENGTH(ck1:byte list) = 32 /\ LENGTH(h1:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck1"; "h1"] THEN REWRITE_TAC[LENGTH_WG_EPHEMERAL];
    ALL_TAC] THEN
  WG_STEPS_TAC CC_EXEC (54--58) THEN
  CC_MIX_DH_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
     `ck1:byte list`; `spriv:byte list`; `ee:byte list`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`;
     `cfn:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cc_ret) 59 THEN
  ABBREV_TAC `rdh = read RAX s59` THEN
  WG_STEPS_TAC CC_EXEC (60--61) THEN CC_BOOL_RIP_TAC `rdh:int64`;;

let cc_dh_fail = `wg_dh spriv ee = wg_zero32`;;

let CC_DH_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cc_dh_fail] THEN
  CC_FAIL1_TAC
   (MATCH_MP_TAC WG_CONSUME_INITIATION_KERNEL_STATIC_NONE THEN
    MATCH_MP_TAC WG_CONSUME_INITIATION_STATIC_DH_ZERO THEN
    ASM_REWRITE_TAC[]) [] 62;;

let CC_DH_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cc_dh_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  WG_ABBREV_NORM_TAC `ck1:byte list` [wg_ephemeral] THEN
  WG_ABBREV_NORM_TAC `h1:byte list` [wg_ephemeral] THEN
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME (mk_neg cc_dh_fail)] THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term ((=) `wg_kdf2`)) (concl th)
    then CONJUNCTS_THEN ASSUME_TAC th else failwith "CC_DH_OK_TAC") THEN
  ABBREV_TAC `ck2 = FST(wg_kdf2 ck1 (wg_dh spriv ee))` THEN
  ABBREV_TAC `k1 = SND(wg_kdf2 ck1 (wg_dh spriv ee))` THEN
  SUBGOAL_THEN `LENGTH(ck2:byte list) = 32 /\ LENGTH(k1:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck2"; "k1"] THEN REWRITE_TAC[LENGTH_WG_KDF];
    ALL_TAC] THEN
  WG_ABBREV_NORM_TAC `ck2:byte list` [wg_kdf2] THEN
  WG_ABBREV_NORM_TAC `k1:byte list` [wg_kdf2];;

(* ------------------------------------------------------------------------- *)
(* The static key: chacha20poly1305_decrypt (its result as the variable rsd, *)
(* its plaintext named sk), and the first inlined mix_hash (h2), after which *)
(* consume_initiation_static gives SOME.                                     *)
(* ------------------------------------------------------------------------- *)

let CC_STATIC_DEC_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add stackpointer (word 4272):int64,48 - 16)
                   (word_add src (word 40),48)` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 48:int64)`) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `48 + 16 < 2 EXP 32`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 16 < 2 EXP 32`) THEN
  WG_STEPS_TAC CC_EXEC (62--70) THEN
  CC_DEC_TAC (cc_dec_args `k1:byte list` `SUB_LIST(40,48) (msg:byte list)`
                          `h1:byte list`) 71 THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `wg_aead_decrypt`)) (concl th)
    then CONV_RULE(DEPTH_CONV WORD_RED_CONV) th else th) THEN
  ABBREV_TAC `rsd = read RAX s71` THEN
  WG_STEPS_TAC CC_EXEC (72--74) THEN CC_BOOL_RIP_TAC `rsd:int64`;;

let cc_sdec = `wg_aead_decrypt k1 0 (SUB_LIST(40,48) msg) h1`;;

let cc_sdec_fail = mk_eq(cc_sdec,`NONE:(byte list)option`);;

let CC_SDEC_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cc_sdec_fail] THEN
  CC_FAIL1_TAC
   (MATCH_MP_TAC WG_CONSUME_INITIATION_KERNEL_STATIC_NONE THEN
    REWRITE_TAC[wg_consume_initiation_static; wg_handshake_init;
                wg_ephemeral; wg_kdf2; wg_decrypt] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]) [] 75;;

let CC_STATIC_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cc_sdec_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  CC_DECRYPTED_TAC cc_sdec `sk:byte list` 32 THEN
  WG_STEPS_TAC CC_EXEC (75--79) THEN
  CC_MIXH_TAC 80 92 97 101 `h1:byte list`
    `SUB_LIST(40,48) (msg:byte list)` `48` THEN
  ABBREV_TAC `h2 = wg_mix_hash h1 (SUB_LIST(40,48) (msg:byte list))` THEN
  SUBGOAL_THEN `LENGTH(h2:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "h2" THEN REWRITE_TAC[LENGTH_WG_MIX_HASH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `wg_consume_initiation_static spriv spub msg = SOME(ee,sk,ck2,h2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[wg_consume_initiation_static; wg_handshake_init;
                wg_ephemeral; wg_kdf2; wg_decrypt] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The lookup of the peer, from the assumption about it for the static key   *)
(* of the message, and the test for NULL.                                    *)
(* ------------------------------------------------------------------------- *)

let CC_LOOKUP_TAC =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t ->
             try fst(dest_const t) = "wg_pubkey_lookup_contract"
             with Failure _ -> false)) (concl th)
    then ASSUME_TAC(REWRITE_RULE[wg_pubkey_lookup_contract]
           (MP (SPECL [`ee:byte list`; `sk:byte list`; `ck2:byte list`;
                       `h2:byte list`] th)
               (ASSUME `wg_consume_initiation_static spriv spub msg =
                        SOME(ee,sk,ck2,h2)`)))
    else failwith "CC_LOOKUP_TAC") THEN
  WG_STEPS_TAC CC_EXEC (103--105) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `word(pc + wg_pubkey_hashtable_lookup):int64`))
           (concl th)
    then WG_CONTRACT_SIM_TAC CC_EXEC th (`read RSI s` :: cc_ret) 106
    else failwith "CC_LOOKUP_TAC") THEN
  WG_STEPS_TAC CC_EXEC (107--109);;

let CC_NOPEER_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `val(peer:int64) = 0`] THEN
  CC_FAIL1_TAC (REWRITE_TAC[wg_consume_initiation_kernel] THEN
                ASM_REWRITE_TAC[GSYM VAL_EQ_0]) [] 110;;

(* ------------------------------------------------------------------------- *)
(* mix_precomputed_dh: the test of the peer's precomputed secret against the *)
(* zero point (its result as the variable r3), then kdf with it (ck3, k2).   *)
(* ------------------------------------------------------------------------- *)

let CC_SS_TEST_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~(val(peer:int64) = 0)`] THEN
  SUBGOAL_THEN `~(peer:int64 = word 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  WG_STEPS_TAC CC_EXEC (110--112) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC CC_EXEC (113--114) THEN
  CC_MEMNEQ_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `num_of_bytelist ss`; `0`;
     `pc:num`] @ cc_ret) 115 THEN
  ABBREV_TAC `r3 = read RAX s115` THEN WG_STEPS_TAC CC_EXEC (116--117) THEN
  SUBGOAL_THEN `(ss = wg_zero32 <=> val(r3:int64) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0; wg_zero32] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WG_NUM_OF_BYTELIST_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let CC_SS_FAIL_TAC =
  WG_RIP_REWRITE_TAC
   [EQ_MP (ASSUME `(ss = wg_zero32 <=> val(r3:int64) = 0)`)
          (ASSUME `ss = wg_zero32`)] THEN
  CC_FAIL4_TAC
   (REWRITE_TAC[wg_consume_initiation_kernel] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[WG_CONSUME_INITIATION_TIMESTAMP_SS_ZERO])
   [ASSUME `ss = wg_zero32`] 118;;

let CC_KDF_SS_TAC =
  WG_RIP_REWRITE_TAC
   [REWRITE_RULE[ASSUME `~(ss = wg_zero32)`]
      (ASSUME `(ss = wg_zero32 <=> val(r3:int64) = 0)`)] THEN
  SUBGOAL_THEN `~(val(r3:int64) = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ss = wg_zero32 <=> val(r3:int64) = 0` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  WG_STEPS_TAC CC_EXEC (118--127) THEN
  CC_KDF_TAC
   ([`read RDI s`; `read RSI s`; `read RCX s`; `word 32:int64`;
     `word_add stackpointer (word 4208):int64`; `ss:byte list`;
     `ck2:byte list`; `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cc_ret)
   128 THEN
  WG_IMP_ASSUM_REWRITE_TAC
   [ASSUME `~(word_add stackpointer (word 4208) = word 0:int64)`;
    ASSUME `~(word_add stackpointer (word 4176) = word 0:int64)`] THEN
  ABBREV_TAC `ck3 = wg_kdf_t (wg_hmac ck2 ss) 1` THEN
  ABBREV_TAC `k2 = wg_kdf_t (wg_hmac ck2 ss) 2` THEN
  SUBGOAL_THEN `LENGTH(ck3:byte list) = 32 /\ LENGTH(k2:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck3"; "k2"] THEN
    REWRITE_TAC[WG_KDF_T_CLAUSES; LENGTH_WG_HMAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The timestamp: chacha20poly1305_decrypt (its result as the variable rtd,  *)
(* its plaintext named tb), and the second inlined mix_hash (h3).            *)
(* ------------------------------------------------------------------------- *)

let CC_TS_DEC_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add stackpointer (word 4164):int64,28 - 16)
                   (word_add src (word 88),28)` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 28:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `28 + 16 < 2 EXP 32`) THEN
  WG_STEPS_TAC CC_EXEC (129--136) THEN
  CC_DEC_TAC (cc_dec_args `k2:byte list` `SUB_LIST(88,28) (msg:byte list)`
                          `h2:byte list`) 137 THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `wg_aead_decrypt`)) (concl th)
    then CONV_RULE(DEPTH_CONV WORD_RED_CONV) th else th) THEN
  ABBREV_TAC `rtd = read RAX s137` THEN
  WG_STEPS_TAC CC_EXEC (138--140) THEN CC_BOOL_RIP_TAC `rtd:int64`;;

let cc_tdec = `wg_aead_decrypt k2 0 (SUB_LIST(88,28) msg) h2`;;

let cc_tdec_fail = mk_eq(cc_tdec,`NONE:(byte list)option`);;

let CC_TS_NONE_TAC =
  REWRITE_TAC[wg_consume_initiation_kernel] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[wg_consume_initiation_timestamp; wg_kdf2; wg_decrypt] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[COND_ID];;

let CC_TDEC_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cc_tdec_fail] THEN
  CC_FAIL4_TAC CC_TS_NONE_TAC [] 141;;

let CC_TS_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cc_tdec_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  CC_DECRYPTED_TAC cc_tdec `tb:byte list` 12 THEN
  WG_STEPS_TAC CC_EXEC (141--145) THEN
  CC_MIXH_TAC 146 158 164 168 `h2:byte list`
    `SUB_LIST(88,28) (msg:byte list)` `28` THEN
  ABBREV_TAC `h3 = wg_mix_hash h2 (SUB_LIST(88,28) (msg:byte list))` THEN
  SUBGOAL_THEN `LENGTH(h3:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "h3" THEN REWRITE_TAC[LENGTH_WG_MIX_HASH]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The replay and flood checks (under down_read of the handshake's lock):    *)
(* memcmp with the latest timestamp (its result mc1), the time now1, and the *)
(* two branches, on mc1 and on the flag of the comparison with the time.     *)
(* ------------------------------------------------------------------------- *)

let CC_CHECKS_TAC =
  WG_STEPS_TAC CC_EXEC (170--171) THEN WG_PLT_TAC CC_EXEC 171 THEN
  WG_CALL_TAC "down_read" CC_EXEC (`read RDI s` :: cc_ret) 173 THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 12:int64)`) THEN
  WG_STEPS_TAC CC_EXEC (174--179) THEN WG_PLT_TAC CC_EXEC 179 THEN
  WG_CALL_TAC "memcmp" CC_EXEC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `tb:byte list`;
     `lts:byte list`] @ cc_ret) 181 THEN
  ABBREV_TAC `mc1 = read RAX s181` THEN
  WG_STEPS_TAC CC_EXEC (182--187) THEN WG_PLT_TAC CC_EXEC 187 THEN
  WG_CALL_TAC "ktime" CC_EXEC (`read RDI s` :: cc_ret) 189 THEN
  ABBREV_TAC `now1 = read RAX s189` THEN
  WG_STEPS_TAC CC_EXEC (190--194) THEN WG_PLT_TAC CC_EXEC 194 THEN
  WG_CALL_TAC "up_read" CC_EXEC (`read RDI s` :: cc_ret) 196 THEN
  WG_STEPS_TAC CC_EXEC (197--199);;

(* The branch on mc1 (jle on the 32-bit result of memcmp, kept on the stack) *)
(* and on the flag of the comparison with the time (by setb).                *)

let CC_ZX_SUB32 = prove
 (`!x:int64. word_zx(word_zx(word_subword x (0,32):int32):int64):int32 =
             word_zx x`,
  GEN_TAC THEN BITBLAST_TAC);;

let CC_JLE_COND = prove
 (`!w:int32. (ival w < &0 \/ val w = 0) <=> ~(&0 < ival w)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0] THEN INT_ARITH_TAC);;

let CC_MC1_RIP_TAC =
  WG_RIP_REWRITE_TAC[CC_ZX_SUB32; CC_JLE_COND] THEN
  FIRST_ASSUM(fun th ->
    if is_iff(concl th) &&
       lhand(concl th) = `&0 < ival(word_zx(mc1:int64):int32)`
    then WG_RIP_REWRITE_TAC[th] else failwith "CC_MC1_RIP_TAC");;

let cc_time_ok =
 `val(word_add (lic:int64) (word 20000000)) <= val(now1:int64)`;;

let CC_FLOOD_RIP_TAC b =
  WG_RIP_REWRITE_TAC
   [if b then REWRITE_RULE[NOT_LE] (ASSUME (mk_neg cc_time_ok))
    else REWRITE_RULE[GSYM NOT_LT] (ASSUME cc_time_ok)] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]);;

let CC_REJECT_NONE_TAC =
  REWRITE_TAC[wg_consume_initiation_kernel] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[wg_consume_initiation_timestamp; wg_kdf2; wg_decrypt] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];;

let CC_REPLAY_TAC =
  WG_RIP_REWRITE_TAC[ASSUME `~wg_bytes_lt (lts:byte list) tb`] THEN
  CC_FAIL4N_TAC CC_REJECT_NONE_TAC 200;;

let CC_FLOOD_TAC =
  CC_FLOOD_RIP_TAC true THEN CC_FAIL4N_TAC CC_REJECT_NONE_TAC 202;;

(* ------------------------------------------------------------------------- *)
(* Success: down_write, the copies of the ephemeral key, the timestamp (the  *)
(* second memcmp, under the write lock, gives the same result), the hash,    *)
(* the chaining key and the sender index into the handshake, and the time    *)
(* now2 for the last consumption.                                            *)
(* ------------------------------------------------------------------------- *)

(* The order of byte strings is asymmetric.                                  *)

let CC_BYTES_LT_ASYM = prove
 (`!l1 l2:byte list.
     wg_bytes_lt l1 l2 ==> ~(wg_bytes_lt l2 l1) /\ ~(l1 = l2)`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[wg_bytes_lt] THEN
    MESON_TAC[NOT_CONS_NIL];
    LIST_INDUCT_TAC THEN REWRITE_TAC[wg_bytes_lt; CONS_11] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':byte list`) THEN
    MESON_TAC[LT_ANTISYM; LT_REFL]]);;

let CC_COPIES_TAC =
  CC_FLOOD_RIP_TAC false THEN
  WG_STEPS_TAC CC_EXEC [202; 203] THEN WG_PLT_TAC CC_EXEC 203 THEN
  WG_CALL_TAC "down_write" CC_EXEC (`read RDI s` :: cc_ret) 205 THEN
  WG_BYTES32_WORDS_TAC `word_add stackpointer (word 4304):int64`
                       `s205:x86state` THEN
  WG_STEPS_TAC CC_EXEC (206--217) THEN WG_PLT_TAC CC_EXEC 217 THEN
  WG_CALL_TAC "memcmp" CC_EXEC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `tb:byte list`;
     `lts:byte list`] @ cc_ret) 219 THEN
  ABBREV_TAC `mc2 = read RAX s219` THEN WG_STEPS_TAC CC_EXEC (220--221) THEN
  STRIP_ASSUME_TAC(ONCE_REWRITE_RULE[EQ_SYM_EQ]
    (MATCH_MP CC_BYTES_LT_ASYM (ASSUME `wg_bytes_lt (lts:byte list) tb`))) THEN
  WG_RIP_REWRITE_TAC[VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if is_iff(concl th) &&
       lhand(concl th) = `word_zx(mc2:int64):int32 = word 0`
    then WG_RIP_REWRITE_TAC[th] else failwith "CC_COPIES_TAC") THEN
  WG_RIP_REWRITE_TAC[ASSUME `~wg_bytes_lt (tb:byte list) lts`;
                     ASSUME `~(tb:byte list = lts)`] THEN
  WG_WORD_FACT_TAC WG_READ_BYTES64_BYTELIST
    `word_add stackpointer (word 4164):int64` 12 `tb:byte list` 0
    `s221:x86state` THEN
  WG_WORD_FACT_TAC WG_READ_BYTES32_BYTELIST
    `word_add stackpointer (word 4164):int64` 12 `tb:byte list` 8
    `s221:x86state` THEN
  WG_STEPS_TAC CC_EXEC (222--225) THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
            (SPECL [`word_add peer (word 520):int64`; `tb:byte list`;
                    `s225:x86state`] WG_BYTES12_OF_WORDS))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add peer (word 360),32)) s225 =
                num_of_bytelist ee` ASSUME_TAC THENL
   [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC] THEN
  WG_BYTES32_WORDS_TAC `word_add stackpointer (word 4240):int64`
                       `s225:x86state` THEN
  WG_BYTES32_WORDS_TAC `word_add stackpointer (word 4208):int64`
                       `s225:x86state` THEN
  WG_WORD_FACT_TAC WG_READ_BYTES32_BYTELIST `src:int64` 116 `msg:byte list`
    4 `s225:x86state` THEN
  WG_STEPS_TAC CC_EXEC (226--245) THEN WG_PLT_TAC CC_EXEC 245 THEN
  WG_CALL_TAC "ktime" CC_EXEC (`read RDI s` :: cc_ret) 247 THEN
  ABBREV_TAC `now2 = read RAX s247` THEN
  WG_STEPS_TAC CC_EXEC (248--249) THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add peer (word 456),32)) s249 =
                num_of_bytelist h3` ASSUME_TAC THENL
   [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add peer (word 488),32)) s249 =
                num_of_bytelist ck3` ASSUME_TAC THENL
   [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC];;

(* From join6 (step j): the state, up_write of the handshake's lock and the  *)
(* tail.                                                                     *)

let CC_UPW_TAIL_TAC j =
  WG_STEPS_TAC CC_EXEC (j--(j+3)) THEN WG_PLT_TAC CC_EXEC (j+3) THEN
  WG_CALL_TAC "up_write" CC_EXEC (`read RDI s` :: cc_ret) (j+5) THEN
  WG_STEPS_TAC CC_EXEC [j+6] THEN
  CC_TAIL_TAC (j+7) None;;

(* The result of wg_consume_initiation_kernel, and the postcondition.        *)

let CC_SUCCESS_FINAL_TAC =
  SUBGOAL_THEN
   `wg_consume_initiation_kernel spriv spub msg peer ss lts lic now1 =
    SOME(ee,tb,ck3,h3)` ASSUME_TAC THENL
   [REWRITE_TAC[wg_consume_initiation_kernel] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[wg_consume_initiation_timestamp; wg_kdf2; wg_decrypt] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXISTS_TAC [`now1:int64`; `now2:int64`] THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_HANDSHAKE_CONSUME_INITIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_HANDSHAKE_CONSUME_INITIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CC_SETUP_TAC THEN
  WG_STEPS_TAC CC_EXEC (1--38) THEN WG_PLT_TAC CC_EXEC 38 THEN
  WG_CALL_TAC "down_read" CC_EXEC (`read RDI s` :: cc_ret) 40 THEN
  WG_STEPS_TAC CC_EXEC (41--42) THEN
  ASM_CASES_TAC `hid:bool` THENL [ALL_TAC; CC_NOID_TAC] THEN
  CC_INIT_TAC THEN CC_EPH_DH_TAC THEN
  ASM_CASES_TAC cc_dh_fail THENL [CC_DH_FAIL_TAC; ALL_TAC] THEN
  CC_DH_OK_TAC THEN CC_STATIC_DEC_TAC THEN
  ASM_CASES_TAC cc_sdec_fail THENL [CC_SDEC_FAIL_TAC; ALL_TAC] THEN
  CC_STATIC_OK_TAC THEN CC_LOOKUP_TAC THEN
  ASM_CASES_TAC `val(peer:int64) = 0` THENL [CC_NOPEER_TAC; ALL_TAC] THEN
  CC_SS_TEST_TAC THEN
  ASM_CASES_TAC `ss = wg_zero32` THENL [CC_SS_FAIL_TAC; ALL_TAC] THEN
  CC_KDF_SS_TAC THEN CC_TS_DEC_TAC THEN
  ASM_CASES_TAC cc_tdec_fail THENL [CC_TDEC_FAIL_TAC; ALL_TAC] THEN
  CC_TS_OK_TAC THEN CC_CHECKS_TAC THEN CC_MC1_RIP_TAC THEN
  ASM_CASES_TAC `wg_bytes_lt (lts:byte list) tb` THENL
   [ALL_TAC; CC_REPLAY_TAC] THEN
  WG_RIP_REWRITE_TAC[ASSUME `wg_bytes_lt (lts:byte list) tb`] THEN
  WG_STEPS_TAC CC_EXEC (200--201) THEN
  ASM_CASES_TAC cc_time_ok THENL [ALL_TAC; CC_FLOOD_TAC] THEN
  CC_COPIES_TAC THEN
  ASM_CASES_TAC `ival(word_sub (lic:int64) now2) < &0` THENL
   [WG_RIP_REWRITE_TAC [ASSUME `ival(word_sub (lic:int64) now2) < &0`] THEN
    WG_STEPS_TAC CC_EXEC [250] THEN CC_UPW_TAIL_TAC 251 THEN
    CC_SUCCESS_FINAL_TAC;
    WG_RIP_REWRITE_TAC [ASSUME `~(ival(word_sub (lic:int64) now2) < &0)`] THEN
    CC_UPW_TAIL_TAC 250 THEN CC_SUCCESS_FINAL_TAC]);;
