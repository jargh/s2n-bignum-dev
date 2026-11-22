(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_handshake_create_initiation_spec.ml, as for *)
(* AArch64. The code is straight-line apart from the four ways it gives up,  *)
(* which all join the tail (up_write, up_read, zeroing the key on the stack  *)
(* and return): no static identity, curve25519_generate_public failing (a    *)
(* zero key), mix_dh failing (a zero Diffie-Hellman result) and a zero       *)
(* precomputed secret. The kernel functions are simulated with their         *)
(* contracts and the functions of the image with their theorems; the random  *)
(* bytes, the time and the sender index are named as they come, and the      *)
(* bytes that the code writes are related to the values of                   *)
(* wg_create_initiation with the lemmas of noise_common.ml. On x86-64 the    *)
(* stack arguments of chacha20poly1305_encrypt (the key) and kdf (the data   *)
(* length and the chaining key) are pushed, the timestamp is computed with   *)
(* BSWAP, and the bool results of the callees are the low bytes of RAX.      *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_handshake_create_initiation_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_HANDSHAKE_CREATE_INITIATION_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_handshake_create_initiation";
    layout_range "plt_wait_for_random_bytes"; layout_range "plt_down_read";
    layout_range "plt_down_write"; layout_range "plt_get_random_bytes";
    layout_range "plt_ktime_get_real_ts64"; layout_range "plt_up_write";
    layout_range "plt_up_read"];;

let CI_EXEC = WIREGUARD_NOISE_HANDSHAKE_CREATE_INITIATION_GCC13_O2_EXEC;;

let ci_sim th = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CI_EXEC,0,wireguard_gcc13_O2_mc,th);;

let CI_HSINIT_TAC =
  ci_sim WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_MIX_HASH_TAC =
  ci_sim WIREGUARD_MIX_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_GENPUB_TAC = ci_sim
  WIREGUARD_CURVE25519_GENERATE_PUBLIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_EPH_TAC =
  ci_sim WIREGUARD_MESSAGE_EPHEMERAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_MIX_DH_TAC =
  ci_sim WIREGUARD_MIX_DH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_ENC_TAC =
  ci_sim WIREGUARD_CHACHA20POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_MEMNEQ_TAC =
  ci_sim WIREGUARD_CRYPTO_MEMNEQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CI_INSERT_TAC =
  ci_sim WIREGUARD_INDEX_HASHTABLE_INSERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* kdf with the outputs d1 and d2 only (mix_precomputed_dh).                 *)

let CI_KDF_TAC =
  ci_sim (KDF_SPECIALIZE_RULE WIREGUARD_KDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`d1:int64`; `d2:int64`; `word 0:int64`; `data:int64`;
            `word 32:int64`; `word 0:int64`; `datalen:int64`]);;

(* The arguments of the callees. The key on the stack at stackpointer + 4216 *)
(* is pushed for chacha20poly1305_encrypt, and given by value.               *)

let ci_ret = [`read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let ci_mix_hash_args hb sb =
  [`read RDI s`; `read RSI s`; `read RDX s`; hb; sb;
   `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret;;

let ci_enc_args kb pl adb =
  [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
   `read R9 s`; `word_add stackpointer (word 4216):int64`; kb; pl; adb;
   `pob:int64`; `phb:int64`;
   `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret;;

(* ------------------------------------------------------------------------- *)
(* The setup. With stackpointer 4296 below the entry stack pointer, the      *)
(* frame is at stackpointer + 4160: the timestamp at + 4188, the struct      *)
(* timespec64 at + 4200 and the key at + 4216.                               *)
(* ------------------------------------------------------------------------- *)

let CI_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`dst:int64`; `hs:int64`; `sid:int64`; `spub:byte list`; `hid:bool`;
    `rpub:byte list`; `ss:byte list`; `peer:int64`; `dev:int64`;
    `table:int64`; `pob:int64`; `phb:int64`; `mset:int64`; `mcpy:int64`;
    `cfn:int64`; `wfrb:int64`; `grb:int64`; `ktm:int64`; `drd:int64`;
    `urd:int64`; `dwr:int64`; `uwr:int64`; `ea:int64`; `el:num`; `ev:num`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4296 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  ABBREV_TAC
   `zpa = wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb` THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`wait_for_random_bytes_contract wfrb ea el ev`,"wait_for_random_bytes";
    `get_random_bytes_contract grb ea el ev`,"get_random_bytes";
    `ktime_get_real_ts64_contract ktm ea el ev`,"ktime_get_real_ts64";
    `rwsem_contract drd ea el ev`,"down_read";
    `rwsem_contract urd ea el ev`,"up_read";
    `rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  SUBGOAL_THEN `~(word_add hs (word 248) = word 0:int64) /\
                ~(word_add stackpointer (word 4216) = word 0:int64)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC WG_NONZERO_OFFSET THENL
     [EXISTS_TAC `336`; EXISTS_TAC `4304`] THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* To the test of has_identity: wait_for_random_bytes, down_read of the      *)
(* identity's lock and down_write of the handshake's.                        *)
(* ------------------------------------------------------------------------- *)

let CI_PART1_TAC =
  WG_STEPS_TAC CI_EXEC (1--17) THEN WG_PLT_TAC CI_EXEC 17 THEN
  WG_CALL_TAC "wait_for_random_bytes" CI_EXEC ci_ret 19 THEN
  WG_STEPS_TAC CI_EXEC (20--22) THEN WG_PLT_TAC CI_EXEC 22 THEN
  WG_CALL_TAC "down_read" CI_EXEC (`read RDI s` :: ci_ret) 24 THEN
  WG_STEPS_TAC CI_EXEC (25--28) THEN WG_PLT_TAC CI_EXEC 28 THEN
  WG_CALL_TAC "down_write" CI_EXEC (`read RDI s` :: ci_ret) 30 THEN
  WG_STEPS_TAC CI_EXEC (31--33);;

(* ------------------------------------------------------------------------- *)
(* From join2 (at step n): up_write, up_read, zeroing the key and return.    *)
(* ------------------------------------------------------------------------- *)

let CI_TAIL_TAC n =
  WG_STEPS_TAC CI_EXEC [n; n+1] THEN WG_PLT_TAC CI_EXEC (n+1) THEN
  WG_CALL_TAC "up_write" CI_EXEC (`read RDI s` :: ci_ret) (n+3) THEN
  WG_STEPS_TAC CI_EXEC ((n+4)--(n+6)) THEN WG_PLT_TAC CI_EXEC (n+6) THEN
  WG_CALL_TAC "up_read" CI_EXEC (`read RDI s` :: ci_ret) (n+8) THEN
  WG_STEPS_TAC CI_EXEC ((n+9)--(n+21)) THEN
  ENSURES_FINAL_STATE_TAC;;

(* No static identity: the result 0.                                         *)

let CI_NOID_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~hid`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  WG_STEPS_TAC CI_EXEC [34] THEN CI_TAIL_TAC 35 THEN
  ASM_REWRITE_TAC[WG_BYTE_OF_REG] THEN CONV_TAC WORD_REDUCE_CONV THEN
  EXISTS_TAC `REPLICATE 32 (word 0):byte list` THEN
  REWRITE_TAC[LENGTH_REPLICATE];;

(* Giving up because cond holds, from join1 (at step n): the result 0, as    *)
(* wg_create_initiation is NONE for the random bytes r and any timestamp     *)
(* and sender index.                                                         *)

let CI_FAIL_TAC cond n =
  WG_STEPS_TAC CI_EXEC [n] THEN CI_TAIL_TAC (n+1) THEN
  SUBGOAL_THEN
   `!ts sender. wg_create_initiation spub rpub ss (wg_clamp r) ts sender =
                NONE`
   (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[ASSUME cond] th))
  THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC WG_CREATE_INITIATION_NONE THEN
    UNDISCH_TAC cond THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WG_BYTE_OF_REG] THEN CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXISTS_TAC [`r:byte list`; `word 0:int64`; `word 0:int64`] THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* handshake_init: the chaining key and hash from the data and the remote    *)
(* static key mixed into the hash.                                           *)
(* ------------------------------------------------------------------------- *)

let CI_INIT_TAC =
  WG_STEPS_TAC CI_EXEC (34--43) THEN
  CI_HSINIT_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `rpub:byte list`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret) 44;;

(* ------------------------------------------------------------------------- *)
(* The ephemeral key: wait_for_random_bytes, get_random_bytes into the       *)
(* handshake, the random bytes named (b0, the 30 of rmid and b31, the list   *)
(* r), the clamping, and curve25519_generate_public into the message (its    *)
(* result as the variable r1).                                               *)
(* ------------------------------------------------------------------------- *)

let CI_RANDOM_TAC =
  WG_STEPS_TAC CI_EXEC [45] THEN WG_PLT_TAC CI_EXEC 45 THEN
  WG_CALL_TAC "wait_for_random_bytes" CI_EXEC ci_ret 47 THEN
  WG_STEPS_TAC CI_EXEC (48--50) THEN WG_PLT_TAC CI_EXEC 50 THEN
  WG_CALL_TAC "get_random_bytes" CI_EXEC
   ([`read RDI s`; `read RSI s`] @ ci_ret) 52 THEN
  ABBREV_TAC `b0 = read (memory :> bytes8 (word_add hs (word 56))) s52` THEN
  ABBREV_TAC
   `rmid = read (memory :> bytes (word_add hs (word 57),30)) s52` THEN
  ABBREV_TAC `b31 = read (memory :> bytes8 (word_add hs (word 87))) s52` THEN
  WG_STEPS_TAC CI_EXEC (53--61) THEN
  WG_FACT_NORM_TAC `read (memory :> bytes8 (word_add hs (word 56))) s61`
    `word_and (b0:byte) (word 248)` THEN
  WG_FACT_CONV_TAC `read (memory :> bytes8 (word_add hs (word 87))) s61`
    (REWRITE_CONV[WG_BYTE_OF_REG]) THEN
  WG_FACT_NORM_TAC `read (memory :> bytes8 (word_add hs (word 87))) s61`
    `word_or (word_and (b31:byte) (word 127)) (word 64)` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
            (SPECL [`word_add hs (word 56):int64`; `b0:byte`; `rmid:num`;
                    `b31:byte`; `s61:x86state`] WG_CLAMP_BYTES))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `r = CONS (b0:byte) (APPEND (bytelist_of_num 30 rmid) [b31])` THEN
  SUBGOAL_THEN `LENGTH(r:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP LENGTH_WG_CLAMP (ASSUME `LENGTH(r:byte list) = 32`)) THEN
  CI_GENPUB_TAC
   ([`read RDI s`; `read RSI s`; `wg_clamp r`; `cfn:int64`; `ea:int64`;
     `el:num`; `ev:num`; `pc:num`] @ ci_ret) 62 THEN
  ABBREV_TAC `r1 = read RAX s62` THEN
  WG_STEPS_TAC CI_EXEC (63--64) THEN
  WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = `word_zx (r1:int64):byte` with Failure _ -> false)
    then WG_RIP_REWRITE_TAC[th] else failwith "CI_RANDOM_TAC");;

let ci_gp_fail =
  `wg_clamp r = wg_zero32 \/ wg_dh_pubkey (wg_clamp r) = wg_zero32`;;

let CI_GP_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME ci_gp_fail] THEN CI_FAIL_TAC ci_gp_fail 65;;

let CI_GP_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg ci_gp_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  SUBGOAL_THEN `~(wg_clamp r = wg_zero32) /\
                ~(wg_dh_pubkey (wg_clamp r) = wg_zero32)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC (mk_neg ci_gp_fail) THEN CONV_TAC TAUT; ALL_TAC] THEN
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME `~(wg_clamp r = wg_zero32)`];;

(* ------------------------------------------------------------------------- *)
(* message_ephemeral (in place in the message), mix_dh with the remote       *)
(* static key (its result as the variable r2, kept in EBP), and the new      *)
(* chaining keys and hashes named.                                           *)
(* ------------------------------------------------------------------------- *)

let CI_EPH_DH_TAC =
  ASSUME_TAC(SPEC `wg_clamp r` LENGTH_WG_DH_PUBKEY) THEN
  ASSUME_TAC(SPECL [`wg_h0`; `rpub:byte list`] LENGTH_WG_MIX_HASH) THEN
  ASSUME_TAC LENGTH_WG_CK0_H0 THEN
  WG_STEPS_TAC CI_EXEC (65--69) THEN
  CI_EPH_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
     `wg_dh_pubkey (wg_clamp r)`; `wg_ck0`; `wg_mix_hash wg_h0 rpub`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret) 70 THEN
  ABBREV_TAC `ck1 = FST(wg_ephemeral (wg_ck0,wg_mix_hash wg_h0 rpub)
                            (wg_dh_pubkey (wg_clamp r)))` THEN
  ABBREV_TAC `h1 = SND(wg_ephemeral (wg_ck0,wg_mix_hash wg_h0 rpub)
                           (wg_dh_pubkey (wg_clamp r)))` THEN
  SUBGOAL_THEN `LENGTH(ck1:byte list) = 32 /\ LENGTH(h1:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck1"; "h1"] THEN REWRITE_TAC[LENGTH_WG_EPHEMERAL];
    ALL_TAC] THEN
  WG_STEPS_TAC CI_EXEC (71--75) THEN
  CI_MIX_DH_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
     `ck1:byte list`; `wg_clamp r`; `rpub:byte list`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`;
     `cfn:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret) 76 THEN
  ABBREV_TAC `r2 = read RAX s76` THEN
  WG_STEPS_TAC CI_EXEC (77--79) THEN
  WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = `word_zx (r2:int64):byte` with Failure _ -> false)
    then WG_RIP_REWRITE_TAC[th] else failwith "CI_EPH_DH_TAC");;

let ci_dh_fail = `wg_dh (wg_clamp r) rpub = wg_zero32`;;

let CI_DH_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME ci_dh_fail] THEN CI_FAIL_TAC ci_dh_fail 80;;

let CI_DH_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg ci_dh_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME (mk_neg ci_dh_fail)] THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term ((=) `wg_kdf2`)) (concl th)
    then CONJUNCTS_THEN ASSUME_TAC th else failwith "CI_DH_OK_TAC") THEN
  ABBREV_TAC `ck2 = FST(wg_kdf2 ck1 (wg_dh (wg_clamp r) rpub))` THEN
  ABBREV_TAC `k1 = SND(wg_kdf2 ck1 (wg_dh (wg_clamp r) rpub))` THEN
  SUBGOAL_THEN `LENGTH(ck2:byte list) = 32 /\ LENGTH(k1:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck2"; "k1"] THEN REWRITE_TAC[LENGTH_WG_KDF];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* message_encrypt of the static public key: chacha20poly1305_encrypt to the *)
(* message and mix_hash of the result (es).                                  *)
(* ------------------------------------------------------------------------- *)

let CI_STATIC_TAC =
  SUBGOAL_THEN `nonoverlapping (word_add dst (word 40):int64,32 + 16) (sid,32)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 16 < 2 EXP 32`) THEN
  WG_STEPS_TAC CI_EXEC (80--89) THEN
  CI_ENC_TAC (ci_enc_args `k1:byte list` `spub:byte list` `h1:byte list`)
    90 THEN
  WG_FACT_CONV_TAC
   `read (memory :> bytes (word_add dst (word 40),32 + 16)) s90`
   (NUM_REDUCE_CONV THENC DEPTH_CONV WORD_RED_CONV) THEN
  ABBREV_TAC `es = wg_aead k1 0 spub h1` THEN
  SUBGOAL_THEN `LENGTH(es:byte list) = 48` ASSUME_TAC THENL
   [EXPAND_TAC "es" THEN ASM_REWRITE_TAC[LENGTH_WG_AEAD] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 48:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 48 < 2 EXP 64`) THEN
  WG_STEPS_TAC CI_EXEC (91--94) THEN
  CI_MIX_HASH_TAC (ci_mix_hash_args `h1:byte list` `es:byte list`) 95 THEN
  ABBREV_TAC `h2 = wg_mix_hash h1 es` THEN
  SUBGOAL_THEN `LENGTH(h2:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "h2" THEN REWRITE_TAC[LENGTH_WG_MIX_HASH]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* mix_precomputed_dh: the test of the precomputed secret against the zero   *)
(* point (__crypto_memneq, its result as the variable r3), then kdf with it. *)
(* ------------------------------------------------------------------------- *)

let CI_SS_TEST_TAC =
  WG_STEPS_TAC CI_EXEC (96--98) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC CI_EXEC (99--101) THEN
  CI_MEMNEQ_TAC
   ([`read RDI s`; `read RSI s`; `read RDX s`; `num_of_bytelist ss`; `0`;
     `pc:num`] @ ci_ret) 102 THEN
  ABBREV_TAC `r3 = read RAX s102` THEN WG_STEPS_TAC CI_EXEC (103--105) THEN
  SUBGOAL_THEN `(ss = wg_zero32 <=> val(r3:int64) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0; wg_zero32] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WG_NUM_OF_BYTELIST_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let ci_ss_fail = `ss = wg_zero32`;;

let CI_SS_FAIL_TAC =
  WG_RIP_REWRITE_TAC
   [EQ_MP (ASSUME `(ss = wg_zero32 <=> val(r3:int64) = 0)`)
          (ASSUME ci_ss_fail)] THEN
  CI_FAIL_TAC ci_ss_fail 106;;

let CI_KDF_SS_TAC =
  WG_RIP_REWRITE_TAC
   [REWRITE_RULE[ASSUME (mk_neg ci_ss_fail)]
     (ASSUME `(ss = wg_zero32 <=> val(r3:int64) = 0)`)] THEN
  WG_STEPS_TAC CI_EXEC (106--115) THEN
  CI_KDF_TAC
   ([`read RDI s`; `read RSI s`; `read RCX s`; `word 32:int64`;
     `word_add hs (word 248):int64`; `ss:byte list`; `ck2:byte list`;
     `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
     `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ ci_ret)
   116 THEN
  WG_IMP_ASSUM_REWRITE_TAC
   [ASSUME `~(word_add hs (word 248) = word 0:int64)`;
    ASSUME `~(word_add stackpointer (word 4216) = word 0:int64)`] THEN
  ABBREV_TAC `ck3 = wg_kdf_t (wg_hmac ck2 ss) 1` THEN
  ABBREV_TAC `k2 = wg_kdf_t (wg_hmac ck2 ss) 2` THEN
  SUBGOAL_THEN `LENGTH(ck3:byte list) = 32 /\ LENGTH(k2:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck3"; "k2"] THEN
    REWRITE_TAC[WG_KDF_T_CLAUSES; LENGTH_WG_HMAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* tai64n_now: ktime_get_real_ts64 into the struct timespec64 on the stack   *)
(* (its 16 bytes named tsn; the seconds sec and nanoseconds nsec), and the   *)
(* 12 bytes of the timestamp, the byte-reversed sum of the seconds and the   *)
(* TAI64 label and the byte-reversed low half of the rounded nanoseconds.    *)
(* ------------------------------------------------------------------------- *)

let CI_TIME_TAC =
  WG_STEPS_TAC CI_EXEC (117--120) THEN WG_PLT_TAC CI_EXEC 120 THEN
  WG_CALL_TAC "ktime_get_real_ts64" CI_EXEC (`read RDI s` :: ci_ret) 122 THEN
  ABBREV_TAC
   `tsn = read (memory :> bytes (word_add stackpointer (word 4200),16))
               s122` THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
            (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0;
                          DIV_1]
              (CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                (SPECL [`word_add stackpointer (word 4200):int64`; `16`;
                        `tsn:num`; mk_small_numeral k; `s122:x86state`]
                       WG_READ_BYTES64_OF_NUM)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) [0; 8] THEN
  ABBREV_TAC `sec:int64 = word(tsn MOD 18446744073709551616)` THEN
  ABBREV_TAC
   `nsec:int64 =
    word((tsn DIV 18446744073709551616) MOD 18446744073709551616)` THEN
  WG_STEPS_TAC CI_EXEC (123--135) THEN
  WG_FACT_NORM_TAC
   `read (memory :> bytes64 (word_add stackpointer (word 4188))) s135`
   `word_bytereverse (word_add (sec:int64) (word 0x400000000000000a))` THEN
  WG_FACT_NORM_TAC
   `read (memory :> bytes32 (word_add stackpointer (word 4196))) s135`
   `word_zx (word_subword (nsec:int64) (24,8):byte):int32` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
            (SPECL [`word_add stackpointer (word 4188):int64`; `sec:int64`;
                    `nsec:int64`; `word_subword (nsec:int64) (24,8):byte`;
                    `s135:x86state`] WG_TAI64N_BYTES))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* message_encrypt of the timestamp (et), the sender index from              *)
(* wg_index_hashtable_insert, the state, and the tail.                       *)
(* ------------------------------------------------------------------------- *)

let CI_TIMESTAMP_TAC =
  SUBGOAL_THEN `nonoverlapping (word_add dst (word 88):int64,12 + 16)
                               (word_add stackpointer (word 4188),12)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(SPECL [`sec:int64`; `nsec:int64`] LENGTH_WG_TAI64N) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 12:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `12 + 16 < 2 EXP 32`) THEN
  WG_STEPS_TAC CI_EXEC (136--138) THEN
  CI_ENC_TAC (ci_enc_args `k2:byte list` `wg_tai64n sec nsec`
                          `h2:byte list`) 139 THEN
  WG_FACT_CONV_TAC
   `read (memory :> bytes (word_add dst (word 88),12 + 16)) s139`
   (NUM_REDUCE_CONV THENC DEPTH_CONV WORD_RED_CONV) THEN
  ABBREV_TAC `et = wg_aead k2 0 (wg_tai64n sec nsec) h2` THEN
  SUBGOAL_THEN `LENGTH(et:byte list) = 28` ASSUME_TAC THENL
   [EXPAND_TAC "et" THEN REWRITE_TAC[LENGTH_WG_AEAD; LENGTH_WG_TAI64N] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 28:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 28 < 2 EXP 64`) THEN
  WG_STEPS_TAC CI_EXEC (140--143) THEN
  CI_MIX_HASH_TAC (ci_mix_hash_args `h2:byte list` `et:byte list`) 144;;

let CI_INSERT_TAIL_TAC =
  WG_STEPS_TAC CI_EXEC (145--149) THEN
  CI_INSERT_TAC ([`read RDI s`; `read RSI s`; `pc:num`] @ ci_ret) 150 THEN
  ABBREV_TAC
   `sender = read (memory :> bytes32 (word_add hs (word 28))) s150` THEN
  WG_STEPS_TAC CI_EXEC (151--154) THEN
  WG_FACT_NORM_TAC `read (memory :> bytes32 (word_add dst (word 4))) s154`
    `sender:int32` THEN
  CI_TAIL_TAC 155;;

(* The result of wg_create_initiation, and the postcondition.                *)

let CI_SOME_TAC =
  SUBGOAL_THEN `~(val(r3:int64) = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ss = wg_zero32 <=> val(r3:int64) = 0` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wg_create_initiation spub rpub ss (wg_clamp r) (wg_tai64n sec nsec)
                         sender =
    SOME(wg_initiation_msg sender (wg_dh_pubkey (wg_clamp r)) es et, ck3,
         wg_mix_hash h2 et)` ASSUME_TAC THENL
   [REWRITE_TAC[wg_create_initiation; wg_handshake_init; wg_ephemeral;
                wg_encrypt; wg_kdf2] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC
     ["et"; "h2"; "es"; "k2"; "ck3"; "k1"; "ck2"; "h1"; "ck1"] THEN
    REWRITE_TAC[wg_ephemeral; wg_kdf2] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[];
    ALL_TAC];;

let CI_FINAL_TAC =
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
            (SPECL [`dst:int64`; `sender:int32`; `wg_dh_pubkey (wg_clamp r)`;
                    `es:byte list`; `et:byte list`; `s176:x86state`]
                   WG_INITIATION_MSG_BYTES))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_WG_DH_PUBKEY]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[WG_BYTE_OF_REG] THEN CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXISTS_TAC [`r:byte list`; `sec:int64`; `nsec:int64`] THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_HANDSHAKE_CREATE_INITIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_HANDSHAKE_CREATE_INITIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CI_SETUP_TAC THEN CI_PART1_TAC THEN
  ASM_CASES_TAC `hid:bool` THENL [ALL_TAC; CI_NOID_TAC] THEN
  WG_RIP_REWRITE_TAC [ASSUME `hid:bool`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  CI_INIT_TAC THEN CI_RANDOM_TAC THEN
  ASM_CASES_TAC ci_gp_fail THENL [CI_GP_FAIL_TAC; ALL_TAC] THEN
  CI_GP_OK_TAC THEN CI_EPH_DH_TAC THEN
  ASM_CASES_TAC ci_dh_fail THENL [CI_DH_FAIL_TAC; ALL_TAC] THEN
  CI_DH_OK_TAC THEN CI_STATIC_TAC THEN CI_SS_TEST_TAC THEN
  ASM_CASES_TAC ci_ss_fail THENL [CI_SS_FAIL_TAC; ALL_TAC] THEN
  CI_KDF_SS_TAC THEN CI_TIME_TAC THEN CI_TIMESTAMP_TAC THEN
  CI_INSERT_TAIL_TAC THEN CI_SOME_TAC THEN CI_FINAL_TAC);;
